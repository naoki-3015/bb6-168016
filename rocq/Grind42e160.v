Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 242). *)
Lemma NUM74X422 : 69440260 = 2 * 9234226 + 50971808.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
