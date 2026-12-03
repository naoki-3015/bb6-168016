Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 594). *)
Lemma NUM78X711 : 542105952 = 2 * 271052974 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
