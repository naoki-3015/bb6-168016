Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 145). *)
Lemma NUM74X667 : 564155992 = 2 * 282077995 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
