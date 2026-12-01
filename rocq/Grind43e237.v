Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 311). *)
Lemma NUM75X2354 : 202363609 = 202363611 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
