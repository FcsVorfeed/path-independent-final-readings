"""核对发行清单和已解压文件。--zip 可指定要逐项比对的发行压缩包。只读。
摘要用于发现缺项或意外变化。SHA256SUMS.txt 本身没有外部数字签名。
"""
from pathlib import Path,PurePosixPath
import argparse,hashlib,re,zipfile,sys
root=Path(__file__).resolve().parents[1]
def check(value,message):
    if not value:raise ValueError(message)
def sha(data):return hashlib.sha256(data).hexdigest()
def main(zipname):
    name='SHA256SUMS.txt'
    data=(root/name).read_bytes()
    listing={}
    for line in data.decode('utf-8-sig').splitlines():
        m=re.fullmatch(r'([a-f0-9]{64})  (.+)',line)
        check(m,'清单格式错误')
        digest,s=m.groups()
        p=PurePosixPath(s)
        check(p.as_posix()==s and not p.is_absolute() and '..' not in p.parts and
              '\\' not in s and ':' not in s and s not in listing and name!=s,'路径错误 '+s)
        listing[s]=digest
    check(listing,'空清单')
    total=0
    for f,digest in listing.items():
        p=(root/f).resolve(strict=True)
        check(p.is_relative_to(root) and p.is_file(),'无效路径 '+f)
        check(sha(p.read_bytes())==digest,'内容不符 '+f)
        total+=p.stat().st_size
    print('清单核对通过。',len(listing),'个文件，合计',total,'字节。不计清单自身及压缩包。')
    if zipname:
        with zipfile.ZipFile(zipname) as z:
            names=z.namelist()
            check(names and len(names)==len(set(names)),'压缩包为空或有重名')
            prefix=names[0].split('/')[0]+'/'
            check(prefix not in ('/','../','./') and ':' not in prefix and '\\' not in prefix,'压缩包根目录错误')
            wanted={prefix+f:s for f,s in listing.items()}
            wanted[prefix+name]=sha(data)
            check(set(names)==set(wanted),'压缩包文件项目与清单有差异')
            for s in names:
                check(sha(z.read(s))==wanted[s],'压缩内容不符 '+s)
            print('压缩包包括同一份清单。',len(names),'个成员逐一核对通过。')
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--zip',type=Path)
    args=cli.parse_args()
    try:main(args.zip)
    except (ValueError,OSError,zipfile.BadZipFile) as e:
        print('核对失败',e,file=sys.stderr)
        raise SystemExit(1)

