Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 313). *)
Lemma NUM75X2360 : 202363605 = 202363607 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
