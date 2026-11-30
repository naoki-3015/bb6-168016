Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 163). *)
Lemma NUM72X1283 : 245140838 = S 245140837.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
