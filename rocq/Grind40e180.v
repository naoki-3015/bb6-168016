Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 260). *)
Lemma NUM72X1049 : 45958804 = 45958806 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
