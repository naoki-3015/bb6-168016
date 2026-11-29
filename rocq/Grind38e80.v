Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 81). *)
Lemma NUM70X391 : 53167452 = S 53167451.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
