Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 285). *)
Lemma NUM75X727 : 283782430 = 2 * 141891213 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
