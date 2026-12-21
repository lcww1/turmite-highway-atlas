import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLLRLRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1008,-249,7,14⟩,0x1c38fdfbfff7effffffffdf9f,⟨[.left,.left,.left,.left,.right,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 1973627941
def period : Nat := 340

def a0 : Packed := ⟨(-1003,-236),.west,0x404000000000e0c05000000000d0b06040400000d0a0a09040000000e0b0804000000000b08040000000e0b05010000000b0a050100000f0c080904000009090404040000030300000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1005,-244),.east,0x10404000000000509040000000f0e06000000000e0d07040400000d0a0c0c050000000e0c0b06000000000b08080400000e0b07070400000b0a070400000f0c080904000009090404040000030300000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1003,-248),.east,0x10404000000000509040000000f0e06000000000e0d07040400000d0a0c0c050000000e0c0b06000000000b0808040000100e09080400020e0d0a050100110e090a0501000a0c0605090400040603010404000001020000000000000000000000⟩
def a192 : Packed := ⟨(-1007,-242),.east,0x10404000000000509040000000f0e06000000000e0d07040400000d0a0c0c050000000e0c0b06040400000b090a080400100e0c0b0400020e0e0c06010011100b0a0501000a0f0c08090400040a0a040404000004040000000000000000000000⟩
def a256 : Packed := ⟨(-1005,-248),.west,0x10404000000000509040000000f0e06000000000e0d07040400000d0a0c0c050000000e0c0b06040400000b090a090400100e0c0b0804020e0e0d0a080411100b0b0905010a0f0c08090501040a0b050509040004060201040400000101000000⟩
def a320 : Packed := ⟨(-1003,-242),.east,0x10404000000000509040000000f0e06000000000e0d07040400000d0a0c0c050000000e0c0b06040400000d0a0a09040010100e0b0804020e10100b080411120e0e0b05010a11100b0a0501040a0f0c0809040004090904040400000303000000⟩
def a340 : Packed := ⟨(-1005,-238),.west,0x10404000000000509040000000f0e07000000000e0f09040400000f0e0e0c05000002110d0b06040400010d0a0a09040010100e0b0804020e10100b080411120e0e0b05010a11100b0a0501040a0f0c0809040004090904040400000303000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a340 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a340 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a340 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLLRLRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRLRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRLRLRLLL.blank_if_entry
