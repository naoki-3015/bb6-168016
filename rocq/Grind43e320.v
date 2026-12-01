Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 387). *)
Lemma NUM75X717 : 132172416 = S 132172415.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
