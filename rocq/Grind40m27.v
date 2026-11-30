Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s9905 : 343418930 + 2 <= 416140760.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
