Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s9896 : 23662319 + 2 <= 60732780.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
