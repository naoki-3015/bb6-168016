Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 50). *)
Lemma NUM64X383 : 56957930 = 2 * 28478961 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
