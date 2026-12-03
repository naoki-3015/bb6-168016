Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 869). *)
Lemma NUM78X3530 : 106635176 = 106635178 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
