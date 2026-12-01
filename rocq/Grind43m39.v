Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s12467 : 329971547 <= 399672012.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
