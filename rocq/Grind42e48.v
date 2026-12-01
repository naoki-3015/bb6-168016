Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 141). *)
Lemma NUM74X668 : 564155996 = 2 * 282077995 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
