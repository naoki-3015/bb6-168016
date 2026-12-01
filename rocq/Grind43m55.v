Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s13723 : 123866178 + 2 <= 151939648.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
