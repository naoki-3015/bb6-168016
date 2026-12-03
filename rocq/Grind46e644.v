Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 595). *)
Lemma NUM78X713 : 542105952 = S 542105951.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
