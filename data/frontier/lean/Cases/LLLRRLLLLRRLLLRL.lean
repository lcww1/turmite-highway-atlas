import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLLRRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-355,-253,9,10⟩,0xd9fcfffffffffffbfcfe3f,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 607026173
def period : Nat := 408

def a0 : Packed := ⟨(-347,-246),.west,0x40a00000000000701080f050200000009040c030b0301000001060e050b050100000c0d02080e0501000005080a000e03010000020306060302000000000101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-351,-250),.east,0x40a00000000000802091005020000000a050e060d030100000106100a11080100000c0d030b130902000005080a001107020000020306070606010000000101020201010000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-351,-250),.east,0x40a00000000000802091006030000000a050e060e050200000106100a130b0301000c0d030d150b05010005080a02170d050100020306080d0d030100000101030302020000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-349,-248),.east,0x50b000101000008020a120a070100000a07110812080200000108140c130b0301000c0e040e150b05010005090b02180e0501000203070a100e030100000102060603020000000001010101000000000000000000000000⟩
def a256 : Packed := ⟨(-353,-250),.east,0x50b000101000008020a120a070100000a0812091308020000030a150e160d0301000e1005101a11080100060b0c031b130902000305080a100f040200000203060603020000000001010101000000000000000000000000⟩
def a320 : Packed := ⟨(-355,-250),.west,0x50b000101000008020a120a070100000a0812091309030000030a150e160e0502000e1005101a130b0301060b0c031d150b05010305080a12150a040000020306080b090100000001010303010100000000000000000000⟩
def a384 : Packed := ⟨(-349,-250),.east,0x50b000101000008020a120a070100000a081209140a030000030a1711180f0502000e1007141c130b0301060b0d051e150b05010305090c12180e0501000203070a100e0301000001020606030200000000010101010000⟩
def a408 : Packed := ⟨(-349,-248),.west,0x50b000101000008020a120a070100000a081209140a030000030a1711180f0502000e1309141c130b0301060e11061e150b050103060c0d12180e0501000305080a100e0301000002030606030200000000010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a408 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a408 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a408 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLLRRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLLRRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLLRRLLLRL.blank_if_entry
