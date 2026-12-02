Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 267). *)
Lemma NUM76X491 : 127774826 = 127774828 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
