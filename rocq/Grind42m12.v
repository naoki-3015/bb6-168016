Require Import Arith Lia.
Require Import Grind42h.
Lemma P74s7043 : 4871144063 <= 5775072810.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
