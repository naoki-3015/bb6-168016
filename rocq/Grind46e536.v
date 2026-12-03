Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 498). *)
Lemma NUM78X3145 : 840830597 = 840830599 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
