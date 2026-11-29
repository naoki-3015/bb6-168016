Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 125). *)
Lemma NUM69X583 : 93320204 = 2 * 46660099 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
