Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 53). *)
Lemma NUM70X29 : 301153382 = 2 * 4825393 + 291502596.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
