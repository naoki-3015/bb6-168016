Require Import Arith Lia.
Require Import Grind40h.
Lemma P72u5186 : 1 <= 1260622271.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
