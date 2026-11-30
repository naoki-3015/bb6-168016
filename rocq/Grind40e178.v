Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 259). *)
Lemma NUM72X1044 : 45958806 = 45958808 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
