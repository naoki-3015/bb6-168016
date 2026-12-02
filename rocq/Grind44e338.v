Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 98). *)
Lemma NUM76X15 : 10183002225 = 10183002227 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
