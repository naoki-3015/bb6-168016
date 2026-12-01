Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 221). *)
Lemma NUM74X275 : 82500694 = 2 * 41250343 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
