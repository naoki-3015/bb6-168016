Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 98). *)
Lemma NUM69X280 : 156233213 = 156233215 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
