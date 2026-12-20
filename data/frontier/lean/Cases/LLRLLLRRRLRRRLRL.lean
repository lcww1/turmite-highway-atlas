import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-11,410,8,15⟩,0x3f7fffffffff3f1f1f1f1f1f1f1e1e,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 117267188
def period : Nat := 212

def a0 : Packed := ⟨(-8,410),.north,0x10100000000010204040200000005060706020000000909090400000000000006010302000000000005070300000000000906030000000000050202000000000004000000000000000301000000000000030100000000000004020000000000000402000000⟩
def a64 : Packed := ⟨(-6,420),.south,0x101010100000000030505040200000007090807030000000a0a0a0501030200000006010405020000000006080300000000000a07030000000000060302000000000005030200000000000505020000000000050401000000000005040100000000000503000000⟩
def a128 : Packed := ⟨(-6,422),.south,0x101010100000001020304040200000306080807030000070a0a0a050103020a0a0b06010405020000070206070200000000070a0400000000000a07030000000000060302000000000005030200000000000505020000000000050401000000000005040100000000000503000000⟩
def a192 : Packed := ⟨(-10,412),.south,0x1010000000101020404020001030506070602000307090909040000070a0a0b060103020a0a0b07020507030000070207090603000000070b0502020000000a08040000000000060303010000000005030301000000000505030100000000050401000000000005040100000000000503000000⟩
def a212 : Packed := ⟨(-10,412),.north,0x1010000000101020404020001030506070602000307090909040000070a0a0b060103020a0a0b07020507030000070207090603000000070b0502020000000a08040000000000060303010000000005030301000000000505040200000000050504020000000005050503000000000503020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRLRL.blank_if_entry
