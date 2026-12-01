Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 338). *)
Lemma NUM75X68 : 150955746 = 2 * 4113091 + 142729564.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
