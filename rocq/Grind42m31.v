Require Import Arith Lia.
Require Import Grind42h.
Lemma P74s7029 : 35154049 + 2 <= 243950852.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
