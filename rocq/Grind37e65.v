Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 157). *)
Lemma NUM69X752 : 51478804 = S 51478803.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
