import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-711,-942,11,10⟩,0x360ff3fe7fdffbfffffffffffff,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 2831159311
def period : Nat := 224

def a0 : Packed := ⟨(-702,-937),.west,0x9090005020000000000060707060502000000000604060502020200000000070303050200000000000603020102020000000000050301000000000000000303050200000000000000010102020000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-710,-935),.west,0xa0a0006030000000000070809090804000000000705060707050401000000090604060401010100000705050202020000000000070603010000000000000304070401000000000000010102020000000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-708,-937),.east,0xa0a000603000000000007080a0a0804000000000705070809090602000000090705060706040200000807090604060301000000080806050202020000000304070401000000000000010102020000000000000000000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-704,-939),.west,0xa0a000603000000000007080a0a0804020200000705070809090705020000090705060707060502000807090604060502020200090906060303050200000405080502010102020000020304050200000000000000020202020000000000000000000000000000000000⟩
def a224 : Packed := ⟨(-704,-939),.west,0xa0a000603000000000007080a0a0804020200000705070809090705020000090705060707060502000807090604060502020200090907070303050200000405090603020102020000020405050301000000000002050303050200000000000202010102020000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLRLL.blank_if_entry
