Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 154). *)
Lemma NUM69X753 : 51478805 = S (S 51478803).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
