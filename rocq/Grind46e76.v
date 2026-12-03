Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1066). *)
Lemma NUM78X2937 : 48129649 = 2 * 6658734 + 34812181.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
