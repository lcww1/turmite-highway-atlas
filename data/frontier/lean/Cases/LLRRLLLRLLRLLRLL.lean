import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRLLRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1662,-756,11,11⟩,0x180f87f8ff8ff9ffbff1fe3fc1f83f,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.left,.left,.right,.left,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 21408817155
def period : Nat := 256

def a0 : Packed := ⟨(-1652,-749),.west,0x5010000000000000007030c020100000000040400060e0803010000000306020a010f0a020100000001030009030d06010000000001040f040d0702000000000001030a0c060200000000000001020505010000000000000001010101000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1658,-753),.east,0x6020000000000000007030d04020000000006060107100c05010000000508030c05130c02010000000103010b040e07020100000001040f040d0905010000000001030a0d090501000000000001020607020100000000000001010101000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1662,-751),.west,0x6020000000000000007030d04020000000006060107100c05010000000508030c05130c02010000000103010b040e07020100000001040f06100c07020000000001030e150e0803000000000001040b0c060200000000000001020505010000000000000001010101000000000000000000000000⟩
def a192 : Packed := ⟨(-1660,-753),.east,0x6020000000000000007030d04020000000006060107100c05010000000508030c05130c02010000000103010b040e07020100000001040f06100c07020100000001030e17100a06010000000001040e120b070200000000000103090b060200000000000001020505010000000000000001010101⟩
def a256 : Packed := ⟨(-1654,-751),.west,0x6020000000000000008040d04020000000006060309100c05010000000509040e07130c020100000002040410060e0803010000010306120a110f0a020100010101031019130d06010000000001040f140d0702000000000001030a0c060200000000000001020505010000000000000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a256 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a256 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLRLLRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRLLRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRLLRLLRLL.blank_if_entry
