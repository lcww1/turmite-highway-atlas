import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRLLRRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-247,948,10,9⟩,0xf07c3f1fcff7ffff7f9c6,⟨[.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.right,.left,.right,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 4568840808
def period : Nat := 332

def a0 : Packed := ⟨(-238,950),.north,0x20200000000000000040709060000000000040a0f0f0600000000040b03050900000000050d060a0f040706000000080d060a0b0f060000000e050d000000000000⟩
def a64 : Packed := ⟨(-246,948),.south,0x20200000000000000040709060000000000040a12120600000000050c050a0f03030300060e070d12070a0a030000080d070b0b0f090300000e050d000000020200⟩
def a128 : Packed := ⟨(-244,952),.south,0x3030303000000000004080b0a0300000000040a12130700000000050c050a1307050500060e070d130c0f0d050000080d070c0c110d0500000e050d000000050500⟩
def a192 : Packed := ⟨(-244,952),.south,0x20200000000000000040709060000000000040a11110600000000050c15180b01000000060e070c1408060500060f080d130c0f0d050000080d070c0c110d0500000e050d000000050500⟩
def a256 : Packed := ⟨(-242,950),.north,0x20200000000000000040709060000000000040a12120600000000050c151a0e02050500060e070d15090a0d05060f080e140c0f11090000090f090d0c110f0700000f070e000000060600⟩
def a320 : Packed := ⟨(-244,956),.north,0x1010000000000000004060806000000000004090e0f0600000000040a12150900000000050c151a0f04070600060e070d160a0b0f06060f080e150d0f11090000090f090d0c110f0700000f070e000000060600⟩
def a332 : Packed := ⟨(-240,952),.north,0x20200000000000000040709060000000000040a0f0f0600000000040b13150900000000050d161a0f04070600060f080d160a0b0f06060f080e150d0f11090000090f090d0c110f0700000f070e000000060600⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a332 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a332 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a332 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRLLRRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLLRRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLLRRLRRLL.blank_if_entry
