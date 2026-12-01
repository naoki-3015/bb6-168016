Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 229). *)
Lemma NUM74X337 : 78674486 = 2 * 4617110 + 69440266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
