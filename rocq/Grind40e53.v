Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 146). *)
Lemma NUM72X152 : 442496458 = S 442496457.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
