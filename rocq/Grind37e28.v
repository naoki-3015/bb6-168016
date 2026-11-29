Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 123). *)
Lemma NUM69X585 : 93320205 = S (S 93320203).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
