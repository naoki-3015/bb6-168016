Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 214). *)
Lemma NUM72X991 : 92204024 = 2 * 46102010 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
