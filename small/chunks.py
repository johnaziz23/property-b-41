"""Write the long repair replays as restartable Lake modules.

Each theorem checks the actual 23 entries in one batch; the assembly theorem
uses the existing identity ledger = batch0 ++ ... ++ batch41. No score
or pass/fail decision comes from this generator.
"""
import argparse
from pathlib import Path

def emit(folder, name, text):
    file = folder / f'{name}.lean'
    if file.is_file():
        if file.read_text() != text:
            raise RuntimeError(f"refusing to replace {file}")
    else:
        file.write_text(text)

def prepare(order):
    dest = Path(__file__).resolve().parents[1] / 'PropertyB41' / 'Replay'
    dest.mkdir(exist_ok=True)
    test = 'checkMoves24' if order == 24 else f'N{order}.checkMoves'
    prefix = f'Q{order}B'
    for j in range(42):
        emit(dest, prefix+str(j), f'''import PropertyB41.ParallelEntries
namespace PropertyB41.SmallOrders
open Case28
set_option maxHeartbeats 0
theorem checked{order}_{j} : batch{j}.all {test} = true := by
  rw [← parallel_entries_correct]
  native_decide
end PropertyB41.SmallOrders
''')
    imports=''.join(f'import PropertyB41.Replay.{prefix}{j}\n' for j in range(42))
    names=', '.join(f'checked{order}_{j}' for j in range(42))
    emit(dest, f'Moves{order}', imports+f'''
namespace PropertyB41.SmallOrders
open Case28
set_option maxHeartbeats 0
theorem allMoves{order} : ledger.all {test} = true := by
  simp only [ledger,List.all_append,Bool.true_and,{names}]
end PropertyB41.SmallOrders
''')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('order',type=int,choices=[22,23,24])
    prepare(parser.parse_args().order)
