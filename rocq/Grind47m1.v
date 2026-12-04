Require Import Arith Lia.
Require Import Grind47h.
Lemma P79s15 : 16419596995226 + 1 <= 22446208632778.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
