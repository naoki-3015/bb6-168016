Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 153). *)
Lemma NUM72X705 : 319398615 = 319398617 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
