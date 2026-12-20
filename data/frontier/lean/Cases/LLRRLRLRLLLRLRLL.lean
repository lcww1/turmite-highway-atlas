import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-185,634,11,9⟩,0x3fffffffffffff7fe7fc7f806,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 855302250
def period : Nat := 300

def a0 : Packed := ⟨(-181,635),.north,0x1020201010202010100000405050303050504010000060707050608080502000000090907080b09070300000000090d0d0d0d080300000000000101010e070200000000000000000000010000⟩
def a64 : Packed := ⟨(-183,639),.north,0x101020201010101000000020405050404040201000005060605050606050100000708080606080806030000000a0b08080b090804000000000a0e0e0e0e0a04000000000002020210080200000000000000000000010000⟩
def a128 : Packed := ⟨(-181,639),.north,0x1010202010101010000000204050504040402010000050606050506060502010007080806060a0b08050100000a0b080a0f0f0e08020000000a0e10101210080200000000020202100a0501000000000000000000020100⟩
def a192 : Packed := ⟨(-177,641),.south,0x101000000000000000001020302010102020101000205060504040505040100050708080807070805020007080a09090d0d0b080200000a0b080a1111100a020000000a0e10101210080200000000020202100a0501000000000000000000020100⟩
def a256 : Packed := ⟨(-183,641),.south,0x101020201010202000001020405050303050301000205060707050507060201050708090907070908050107080a09090d0d0b0a0501000a0b080a1111100b040100000a0e10101210090401000000020202100a0502010000000000000000020100⟩
def a300 : Packed := ⟨(-183,637),.north,0x101020201010202010101020405050303050504010205060707050608080502050708090907080b09070307080a09090d0d0d0d0803000a0b080a1111110e070200000a0e101012100a0501000000020202100a0502010000000000000000020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a300 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a300 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a300 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLLRLRLL.blank_if_entry
