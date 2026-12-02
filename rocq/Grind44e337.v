Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 97). *)
Lemma NUM76X14 : 10183002227 = 10183002229 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
