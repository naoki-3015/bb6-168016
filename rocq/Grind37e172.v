Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 87). *)
Lemma NUM69X448 : 295110070 = 295110072 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
