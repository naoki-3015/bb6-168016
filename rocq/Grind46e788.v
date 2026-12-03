Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 724). *)
Lemma NUM78X1975 : 246371162 = 2 * 29730172 + 186910818.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
