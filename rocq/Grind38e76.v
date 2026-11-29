Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 78). *)
Lemma NUM70X392 : 53167453 = S (S 53167451).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
