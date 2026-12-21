import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRRLRRRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-409,-627,8,10⟩,0x1038fcfeff7fffff3f3f,⟨[.left,.left,.left,.left,.right,.left,.right,.right,.left,.right,.right,.right,.right,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 1584822505
def period : Nat := 280

def a0 : Packed := ⟨(-405,-618),.west,0x10000000000000601000000000e070b040000000006080008030000000a0b0f0c0602000000060a0c080200000207050507020000020201010202000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-407,-624),.west,0x20000000000000704020000000f0a0e07020000000a0f060b030000000d11150f0602000000080c0d090200000207050508020000020201010202000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-405,-622),.west,0x20000000000000805020000000f0b1008020000000b12090c030000000e141b1307020000000a12120a020000040a07070a040000040401010404000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-407,-626),.east,0x20000000000000805020000000f0b1008020000000b12090c030000000e151c1509030000000b14160f060200040a08090e090200040401030709040000000002020304000000000000000000⟩
def a256 : Packed := ⟨(-405,-626),.west,0x20000000000000805020000000f0b1109020000000b130a0d040000000e161d150a040000000b16180f070300040a0a0b0e0b060204040205090c080200000105050507020000010101010202⟩
def a280 : Packed := ⟨(-407,-620),.west,0x20000000000000805020000000f0b1109040100000b130b0f060100000e161e170b040000000b161810080300040a0a0b0f0c0602040402060a0c080200000207050507020000020201010202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRRLRRRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRRLRRRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRRLRRRRRLL.blank_if_entry
