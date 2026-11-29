Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 115). *)
Lemma NUM69X603 : 125120448 = 2 * 12273604 + 100573240.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
