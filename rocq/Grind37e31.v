Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 126). *)
Lemma NUM69X584 : 93320204 = S 93320203.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
