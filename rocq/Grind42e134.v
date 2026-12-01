Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 219). *)
Lemma NUM74X324 : 83033122 = 2 * 2179315 + 78674492.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
