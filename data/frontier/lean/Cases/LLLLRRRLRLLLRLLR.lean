import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRLRLLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2667,506,8,13⟩,0xf1f1f1f3f7fffffff7f7f0f06,⟨[.left,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 89757303328
def period : Nat := 356

def a0 : Packed := ⟨(-2662,508),.north,0x103030000000000080903000000000b0d0903000000090d0c090300000b0d0c0c090300000e0c0c0c090300000f0e0d0c0903000000000e0c0903000000000f010b030000000000000a0300000000000000010000⟩
def a64 : Packed := ⟨(-2666,508),.south,0x103030000000000080903000000000b0d0903000000090d0c090300000c0e0c0c09030000100f0e0d090300001010100e0a0400000002100e0d0803000002110210090200000000000c0601000000000000020100⟩
def a128 : Packed := ⟨(-2664,516),.north,0x104040000000000080b07020000000b0d0c08020000090d0c0c0802000c0e0c0c0c080200100f0e0d0c0802001010100e0c0802000002100e0f0a030000021102100a0300000000000c0601000000000000020100⟩
def a192 : Packed := ⟨(-2662,512),.north,0x3030303000000000409090300000000080c09030000000b0d0c09030000090d0c0c0903000c0e0c0d0d090300100f0f0f0d090300101012100c09030000021211110b030000021104120a0300000000000c0601000000000000020100⟩
def a256 : Packed := ⟨(-2666,512),.north,0x3030303000000000409090300000000080c09030000000b0d0c090300000a0e0c0c0903000c100f0e0d090401101010100e0c0701101012100e0f0a030002121112100a0300021104120c0601000000000c0602010000000000020100⟩
def a320 : Packed := ⟨(-2664,516),.south,0x1010101000000030507060100000004090c0802000000080c0c080200000b0d0c0c0802000a0e0c0c0c08020c100f0e0d0c0802101010100e0c0802101012100e0f0a030002121112100a0300021104120c0601000000000c0602010000000000020100⟩
def a356 : Packed := ⟨(-2664,510),.north,0x10103030000000305080903000000050b0d0903000000090d0c090300000b0d0c0c0903000a0e0c0c0c09030c100f0e0d0c0903101010100e0c0903101012100f110b030002121114120a0300021104120c0601000000000c0602010000000000020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a356 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a356 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a356 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRLRLLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLRLLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLRLLLRLLR.blank_if_entry
