"""Diagnostic impact of restricting witness search to the original local inputs."""
from frontier import raw
from paths import original
import sys


def available(key,d):
    for base in ["reduction","smaller/history","smaller/patches"]:
        if original(f"{base}/cert/theta-3_10/D{d}/{key.split('.')[0]}/{key}.cert.json.gz").is_file():return True
    return False


def filtered():
    head,items,stars,_=raw().decode().split("END\n")
    lines=[x for x in items.splitlines() if len(x.split())==1 or available(*x.split())]
    print('Local archive lines',len(lines),file=sys.stderr)
    return head+'END\n'+'\n'.join(lines)+'\nEND\n'+stars+'END\n'


if __name__=="__main__":
    print(filtered(),end='')
