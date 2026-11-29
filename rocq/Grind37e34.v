Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 129). *)
Lemma NUM69X582 : 93320200 = 2 * 46660099 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
