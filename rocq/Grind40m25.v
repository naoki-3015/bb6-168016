Require Import Arith Lia.
Require Import Grind40h.
Lemma P72u4145 : 1 <= 550461479.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
