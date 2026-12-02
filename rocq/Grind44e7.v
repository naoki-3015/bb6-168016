Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 104). *)
Lemma NUM76X353 : 6400829693 = 6400829692 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
